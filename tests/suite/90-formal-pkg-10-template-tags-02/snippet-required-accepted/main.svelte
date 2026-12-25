<script lang="ts">
	let x = 1;
</script>

{#snippet foo
()}{/snippet}{#snippet bar <T extends () => void> (a: T)}{/snippet}