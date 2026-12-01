<script>
	const state = $state({ deep: { value: 1 } });
	const items = $state([1, 2]);
	const fn = () => {};
	fn.state = state;
	function act(node, value) {
		const label = node.nodeName;
		return {
			update(v) {
				console.log('update', label, JSON.stringify(v));
			}
		};
	}
</script>

<button onclick={() => state.deep.value++}>deep</button>
<button onclick={() => items.push(3)}>push</button>
<div use:act={state}></div>
<p use:act={{ list: items }}></p>
<span use:act={[state, items]}></span>
<i use:act={fn}></i>
