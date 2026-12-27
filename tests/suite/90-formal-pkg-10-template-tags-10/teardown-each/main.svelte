<script>
	import { createRawSnippet } from 'svelte';
	const before = typeof document === 'undefined' ? [] : [...document.querySelectorAll('main *')];
	const inserted = (el, v) =>
		console.log('setup ' + el.outerHTML + ' ' + (el.nextSibling !== null) + ' ' + before.indexOf(el) + ' ' + v);
	let xs = $state(['a', 'b', 'c']);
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
				const end = p();
				return () => console.log('stop ' + end);
			}
		};
	});
</script>

<ul>{#each xs as x, i}<li>{@render raw(x + i)}</li>{/each}</ul><button onclick={() => { xs = ['z'] }}>x</button><button onclick={() => { xs = ['z', 'y'] }}>x</button>
