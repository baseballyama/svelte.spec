<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	const two = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<b>1</b><i>2</i>';
			},
			setup: (el) => {
				inserted(el, '');
			}
		};
	});
	const text = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return ' lead<b>1</b>';
			}
		};
	});
</script>

<p>{@render two()}</p><p>{@render text()}</p>
