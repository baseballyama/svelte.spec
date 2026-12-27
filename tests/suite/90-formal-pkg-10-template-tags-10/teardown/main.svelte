<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let on = $state(false);
	let n = $state(1);
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>' + p() + '</i>';
			},
			setup: (el) => {
				inserted(el, p());
				$effect(() => {
					console.log('run ' + (p()));
					const end = p();
					return () => console.log('halt ' + end);
				});
				const end = 'of ' + p();
				return () => console.log('stop ' + end);
			}
		};
	});
</script>

{@render raw('kept')}{#if on}<div>{@render raw(n)}</div>{@render raw('two')}{/if}<button onclick={() => { on = !on }}>x</button><button onclick={() => { n += 1 }}>x</button>
