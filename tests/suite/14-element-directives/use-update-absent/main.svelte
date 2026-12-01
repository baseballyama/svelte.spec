<script>
	let count = $state(0);
	function noParam(node) {
		node.textContent = String(count);
		return { update: () => console.log('noParam update') };
	}
	function late(node, value) {
		const payload = {};
		queueMicrotask(() => (payload.update = () => console.log('late update')));
		return payload;
	}
	function falsy(node, value) {
		return { update: null };
	}
</script>

<button onclick={() => count++}>inc</button>
<div use:noParam></div>
<div use:late={count}></div>
<div use:falsy={count}></div>
