<script>
	let v = $state('bound');
	let s = $state.raw({ value: 'a', title: 't' });

	export const spread = (value, title) => (s = { value, title });
</script>

<input {...s} bind:value={v} />
<output>{v}</output>
