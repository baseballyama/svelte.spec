<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let n = $state('<&');
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '\n\t <b>' + p() + '&amp;</b> mid <i a="1"></i>tail \n';
			},
			setup: (el) => {
				inserted(el, p());
				const end = '';
				return () => console.log('stop ' + end);
			}
		};
	});
</script>

<p>[{@render raw('v')}]</p>{#each [1, 2] as x}{@render raw(x)}{/each}
