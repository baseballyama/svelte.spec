<script lang="ts">
	let y = 1;
</script>

{#if y}{@const a: number = (1, 2)}{a}{/if}
