<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<x.Widget role="bogus" onclick={f} tabindex="1" aria-hidden="yes">x</x.Widget>
<svelte:boundary><x.Img src="a"></x.Img></svelte:boundary>
