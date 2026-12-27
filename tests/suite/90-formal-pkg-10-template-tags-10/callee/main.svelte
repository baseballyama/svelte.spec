<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let n = $state(1);
	const a = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>a' + p() + '</i>';
			},
			setup: (el) => {
				inserted(el, p());
				const end = 'a';
				return () => console.log('stop ' + end);
			}
		};
	});
	const b = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<b>b' + p() + '</b>';
			},
			setup: (el) => {
				inserted(el, p());
				$effect(() => {
					console.log('run ' + (p()));
					const end = 'b';
					return () => console.log('halt ' + end);
				});
				const end = 'b';
				return () => console.log('stop ' + end);
			}
		};
	});
</script>

{#snippet c(p)}<u>{p}</u>{/snippet}
{@render (n < 3 ? a : n < 4 ? b : n < 5 ? undefined : n < 6 ? c : a)?.(n)}<button onclick={() => { n += 1 }}>x</button>
