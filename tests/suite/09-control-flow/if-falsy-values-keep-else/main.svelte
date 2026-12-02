<script>
	const values = [0, '', null, undefined, NaN, false, 0n, -0, 1, 'x', [], {}];
	let i = $state(0);
	const value = $derived(values[i]);
</script>

<button onclick={() => i++}>next</button>
<output>{#if value}<b>truthy</b>{:else}<i>falsy</i>{/if}</output>
