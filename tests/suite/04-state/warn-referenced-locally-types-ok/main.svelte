<script lang="ts">
	let { a }: { a: number } = $state({ a: 0 });
</script>

<button onclick={() => a++}>{a}</button>
