<script>
	let n = $state(1);
	let other = $state(0);
	function act(node) {
		const label = node.nodeName;
		return {
			update(v) {
				console.log('update', label, JSON.stringify(v), other);
			}
		};
	}
</script>

<button onclick={() => n++}>n</button>
<button onclick={() => other++}>other</button>
<p use:act={{ n }}></p>
<i use:act={n}></i>
