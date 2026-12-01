<script>
	const state = $state({ deep: { value: 1 } });
	const items = $state([1, 2]);
	let received = [];
	function act(node, value) {
		return {
			update(v) {
				received.push(v);
				console.log('update', JSON.stringify(v));
			}
		};
	}
</script>

<button onclick={() => state.deep.value++}>deep</button>
<button onclick={() => items.push(3)}>push</button>
<div use:act={state}></div>
<p use:act={{ list: items }}></p>
