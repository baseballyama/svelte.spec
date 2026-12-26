<script lang="ts">
	let n: number = 1;
</script>

<p title={(() => {
	const C = class {
		constructor(public x: number) {}
	};
	return 'x';
})()}>{n}</p>
