<script lang="ts">
	const a = 1;
</script>

<button onclick={() => { [a!, (<any>a)] = [1, 2]; }}>x</button>
