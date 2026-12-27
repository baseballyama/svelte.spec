<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let n = $state(1);
	const deep = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<section class="c' + p() + '"><b>' + p() + '</b> t<i>i</i></section>';
			},
			setup: (el) => {
				inserted(el, 'deep' + p());
			}
		};
	});
	const live = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return '<em>' + p() + '</em>';
			},
			setup: (el) => {
				inserted(el, 'live' + p());
				$effect(() => {
					console.log('run ' + (p()));
					el.textContent = 'n' + p();
				});
			}
		};
	});
</script>

<div>{@render deep('a')}<p>t{@render live(n)}</p></div>{#if n}{#each [1, 2] as x}{@render deep(x)}{@render live(x)}{/each}{/if}{@render deep('z')}
