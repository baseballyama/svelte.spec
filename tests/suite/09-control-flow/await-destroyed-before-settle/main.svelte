<script>
	let promise = $state(null);
	let resolve, reject;
</script>

<button onclick={() => (promise = new Promise((res, rej) => ((resolve = res), (reject = rej))))}>new</button>
<button onclick={() => (promise = null)}>remove</button>
<button onclick={() => resolve('ok')}>resolve</button>
<button onclick={() => reject('error')}>reject</button>
{#if promise}{#await promise}{console.log('await')}{:then r}{console.log('then:' + r)}{:catch err}{console.log('catch:' + err)}{/await}{/if}
