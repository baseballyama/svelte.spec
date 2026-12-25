<script lang="ts">
	let items: { b?: number }[] = [{}, { b: 2 }];
</script>

{#each items as { b /* c */ = 1 }}<p>{b}</p>{/each}
