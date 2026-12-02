<script>
	import B from './B.svelte';

	let { boolean, closed, close } = $props();

	$effect(() => {
		console.log({ boolean, closed });
	});
</script>

<B {closed} {close} />
