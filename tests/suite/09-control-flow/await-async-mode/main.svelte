<script>
	let resolve;
	let promise = $state(new Promise((r) => (resolve = r)));
	let n = $state(1);
</script>

<button onclick={() => resolve('done')}>resolve</button>
<button onclick={() => n++}>inc</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
<p>{#await n then v}<u>{v}</u>{/await}</p>
