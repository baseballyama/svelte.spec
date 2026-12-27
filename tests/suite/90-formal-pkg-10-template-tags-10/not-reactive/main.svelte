<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let n = $state(1);
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		const first = p();
		return {
			render: () => {
				console.log('render');
				return '<i>' + first + p() + '</i>';
			},
			setup: (el) => {
				inserted(el, first + p());
				const end = p();
				return () => console.log('stop ' + end);
			}
		};
	});
	const plain = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<b>' + p() + '</b>';
			}
		};
	});
</script>

{n}{@render raw(n)}{#if n}<p>{n}{@render plain(n)}</p>{/if}{#each [n] as x}{@render raw(x)}{/each}{@render (n > 0 ? plain : raw)(n)}<button onclick={() => { n += 1 }}>x</button>
