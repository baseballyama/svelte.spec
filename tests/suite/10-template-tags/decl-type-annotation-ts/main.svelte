<script lang="ts">
	let n: number = $state(1);
</script>

{const x: number = n * 2, y: string = 'a'}
{let z: number | undefined}
{let s: number = $state(3)}
<p>{x} {y} {String(z)} {s}</p>
