<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let o = $state({ x: 1 });
	let k = $state(2);
	let other = $state('o');
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [a, b] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>' + a() + '/' + b() + '</i>';
			},
			setup: (el) => {
				inserted(el, a() + '/' + b());
				$effect(() => {
					console.log('run ' + ('a' + a()));
					el.textContent = a() + '|' + b();
					const end = 'a' + a();
					return () => console.log('halt ' + end);
				});
				$effect(() => {
					console.log('run ' + ('b' + b()));
				});
			}
		};
	});
</script>

{#snippet body(q)}{@render raw(q, 'in body')}{/snippet}
{@render raw(o.x + k, k)}{@render raw(o.x, other)}{#each ['e'] as k}{@render raw(k, o.x)}{/each}{@render body(k)}<button onclick={() => { k += 1 }}>x</button><button onclick={() => { o = { x: 7 } }}>x</button><button onclick={() => { other = 'p' }}>x</button>
