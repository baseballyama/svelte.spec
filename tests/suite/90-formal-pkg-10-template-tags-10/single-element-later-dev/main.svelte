<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let on = $state(false);
	const two = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<b>1</b><i>2</i>';
			}
		};
	});
	const one = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return ' <b>' + p() + '</b> ';
			},
			setup: (el) => {
				inserted(el, p());
			}
		};
	});
</script>

{@render one('x')}{#if on}{@render two()}{:else}{@render one('y')}{/if}<button onclick={() => { on = !on }}>x</button>
