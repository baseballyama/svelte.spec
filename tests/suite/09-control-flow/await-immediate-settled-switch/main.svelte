<script>
	let p = $state(null);
</script>

<button onclick={() => (p = new Promise((resolve) => resolve('?')))}>resolve now</button>
<button onclick={() => (p = new Promise((resolve) => setTimeout(() => resolve('OK'), 1)))}>resolve later</button>
<button onclick={() => (p = new Promise((_, reject) => reject('??')))}>reject now</button>
<button onclick={() => (p = new Promise((_, reject) => setTimeout(() => reject('Yeah'), 1)))}>reject later</button>
<p>{#await p}...{:then v}resolved [{v}]{:catch err}err [{err}]{/await}</p>
