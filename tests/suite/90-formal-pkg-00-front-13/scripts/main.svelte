<script context="module" foo bar="b">
	export const a = 1;
</script>

<script lang="js" foo>
	let { b } = $props();
</script>

{b}
