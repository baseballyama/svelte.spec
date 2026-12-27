<script>
	let v = $state('x');
	let c = $state(true);
</script>

<svelte:element this={'input'} value={v} />
<svelte:element this={'input'} type="checkbox" checked={c} />
