<script>
	let { v = $bindable() } = $props();
	export const name = 'B';
</script>

<button class="b" onclick={() => (v += 'b')}>B {v}</button>
