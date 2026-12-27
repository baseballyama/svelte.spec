<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let xs = $state([1]);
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
			}
		};
	});
</script>

<p>{#each xs as x}{@render raw(x)}{/each}</p><button onclick={() => { xs = [1, 2] }}>x</button>
