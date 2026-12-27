<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let on = $state(false);
	const edits = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>server</i>';
			},
			setup: (el) => {
				inserted(el, p());
				el.textContent = 'set ' + p();
			}
		};
	});
	const undef = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<b>u</b>';
			},
			setup: undefined
		};
	});
	const nul = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<b>n</b>';
			},
			setup: null
		};
	});
</script>

{@render edits(1)}{@render undef()}{@render nul()}{#if on}<div>{@render edits(2)}<p>{@render edits(3)}</p>{@render nul()}</div>{/if}<button onclick={() => { on = !on }}>x</button>
