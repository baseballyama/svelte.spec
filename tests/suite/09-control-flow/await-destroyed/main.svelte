<script>
	let show = $state(true);
	let reject, resolve;
	const p1 = new Promise((_, r) => (reject = r));
	const p2 = new Promise((r) => (resolve = r));
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => { reject(new Error('x')); resolve('v'); }}>settle</button>
{#if show}{#await p1}<i>p</i>{/await}{#await p2}<i>p</i>{:then v}{console.log('then', v)}{/await}{/if}
