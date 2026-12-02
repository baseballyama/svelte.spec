<script>
	/** @type {(v: any) => void} */
	let fulfil;
	let promise = $state(new Promise((f) => (fulfil = f)));

	function foo(node) {
		return { duration: 100, tick: (t) => node.setAttribute('foo', t.toFixed(1)) };
	}
</script>

<button onclick={() => fulfil(42)}>fulfil</button>
<button onclick={() => (promise = new Promise((f) => (fulfil = f)))}>renew</button>

{#await promise}
	<p class="pending" transition:foo|global>loading...</p>
{:then value}
	<p class="then" transition:foo>{value}</p>
{:catch error}
	<p class="catch" transition:foo>{error.message}</p>
{/await}
