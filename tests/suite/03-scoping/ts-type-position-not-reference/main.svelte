<script lang="ts">
	type T = $foo;
	let x: typeof $count = 1;
	let y: typeof arguments | undefined;
</script>

<p>{x}{String(y)}</p>
