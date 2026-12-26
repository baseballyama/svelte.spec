<script lang="ts">
	let a: any;
	const o: unknown = {};
	let out = '';
	for ((a) of [1]) out += a;
	for ((o as any).p of [2]) out += (o as any).p;
</script>

<p>{out}</p>
