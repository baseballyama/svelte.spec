<script>
	let count = $state(0);
	const tripled = () => count * 3;
	let double = $derived(doubled());
	let triple = $derived(tripled());
	function doubled() {
		return count * 2;
	}
	const inc = () => count++;
</script>

<button onclick={inc}>{double} {triple}</button>
