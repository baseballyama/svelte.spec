<script>
	let { v = $bindable() } = $props();
	export const name = 'A';
</script>

<button class="a" onclick={() => (v += 'a')}>A {v}</button>
