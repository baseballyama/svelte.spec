<script>
	import { createRawSnippet } from 'svelte';
	let n = $state(1);
	const raw = createRawSnippet((...args) => {
		console.log('call ' + args.length);
		const [a, b] = args;
		return {
			render: () => {
				console.log('render');
				return '<i>' + (a === undefined) + (b === undefined) + '</i>';
			}
		};
	});
</script>

{@render raw()}{@render raw(n)}{@render raw(n, undefined)}{@render raw(1, 2, 3)}
