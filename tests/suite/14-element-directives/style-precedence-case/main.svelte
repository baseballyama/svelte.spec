<script lang="ts">
	let c: string | null = $state('green');
</script>

<button onclick={() => (c = c ? null : 'green')}>toggle</button>
<p style="COLOR: blue; left: 1px" style:color={null}></p>
<p style="Color: blue !important; --X: 1; --x: 3" style:color={c} style:--x="2"></p>
