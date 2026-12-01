<script>
	class Box {
		value = $state(1);
		double = $derived(this.value * 2);
	}
	const box = new Box();
</script>

<button onclick={() => (box.double = 50)}>assign</button>
<button onclick={() => box.value++}>inc</button>
<output>{box.double}</output>
