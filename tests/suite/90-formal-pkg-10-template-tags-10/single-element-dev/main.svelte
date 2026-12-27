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
			},
			setup: (el) => {
				inserted(el, '');
			}
		};
	});
	const tail = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return ' <b>1</b> tail';
			}
		};
	});
	const comment = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '<b>1</b><!-- c -->';
			}
		};
	});
	const one = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		return {
			render: () => {
				console.log('render');
				return '\n<b>1<i>2</i> 3</b> ';
			}
		};
	});
</script>

<p>{@render two()}</p><p>{@render tail()}</p><p>{@render comment()}</p><p>{@render one()}</p>
