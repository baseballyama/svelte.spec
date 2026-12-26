<script>
	let deep = $state({
		k: 1,
		bad: new Proxy({}, {
			ownKeys() {
				throw new Error('ownKeys');
			}
		}),
		after: { x: 1 }
	});
	function act(node, value) {
		return { update: () => console.log('update') };
	}
</script>

<p use:act={deep}></p>
<button onclick={() => deep.k++}>k</button>
<button onclick={() => deep.after.x++}>x</button>
