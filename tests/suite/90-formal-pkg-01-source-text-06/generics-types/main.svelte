<script lang="ts" generics="T extends { a: 1 }, U = Record<string, T>">
	let { a }: { a: T } = $props();
</script>
{a}
