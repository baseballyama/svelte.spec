<svelte:options customRenderer="./renderer.js" />
<script>
	let v = $state('d');
	let c = $state(true);
	let valueSpread = $derived({ defaultValue: v });
	let checkedSpread = $derived({ defaultChecked: c, selected: c });
</script>
<input defaultValue={v} />
<input {...valueSpread} />
<input type="checkbox" checked={true} defaultChecked={c} />
<input type="checkbox" {...checkedSpread} />
<select defaultValue={v}><option selected={c}>x</option></select>
