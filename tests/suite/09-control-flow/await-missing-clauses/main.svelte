<script>
	let resolve;
	let reject;
	const fulfilled = new Promise((r) => (resolve = r));
	const rejected = new Promise((_, r) => (reject = r));
</script>

<button onclick={() => { resolve('v'); reject('e'); }}>settle</button>
<p>{#await fulfilled}pending{/await}</p>
<p>{#await fulfilled then v}{v}{/await}</p>
<p>{#await fulfilled catch e}{e}{/await}</p>
<p>{#await rejected then v}{v}{:catch e}{e}{/await}</p>
<p>{#await rejected catch e}{e}{/await}</p>
