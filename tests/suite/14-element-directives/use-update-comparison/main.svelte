<script>
	let a = $state(1);
	let b = $state(2);
	let obj = $state.raw({ n: 1 });
	function act(node, value) {
		console.log('called', value);
		return { update: (v) => console.log('update', v) };
	}
</script>

<button onclick={() => { a = 2; b = 1; }}>swap</button>
<button onclick={() => { a = 3; b = 0; }}>same sum</button>
<button onclick={() => { a = 4; b = 0; }}>new sum</button>
<button onclick={() => (obj = obj)}>same object</button>
<button onclick={() => (obj = { ...obj })}>new object</button>
<div use:act={a + b}></div>
<p use:act={{ wrapped: obj }}></p>
