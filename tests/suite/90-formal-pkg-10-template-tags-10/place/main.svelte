<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let a = $state('1');
	let xs = $state([1, 2]);
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [p] = args;
		return {
			render: () => {
				console.log('render');
				return ' <i title="t' + p() + '">' + p() + '</i>  ';
			},
			setup: (el) => {
				inserted(el, p());
			}
		};
	});
</script>

{#snippet body(q)}<u>{@render raw(q + '!')}</u>{@render raw(q)}{/snippet}
<p>x{@render raw(a)}y</p><p>{@render raw('f')}<b>m</b>{@render raw('l')}</p>{@render raw('r')}{@render raw('s')}<hr />
{#if a}<p>{@render raw('if')}</p>{:else}{@render raw('else')}{/if}{#each xs as x}{@render raw(x)}<br />{/each}{@render body('b')}<button onclick={() => { a = '' }}>x</button><button onclick={() => { xs = [1, 2, 3] }}>x</button>
