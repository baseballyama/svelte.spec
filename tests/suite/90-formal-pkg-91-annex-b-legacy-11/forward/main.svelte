<script>
	import Mid from './Mid.svelte';
	let a = 'main';
</script>

<Mid><b slot="x">{a}</b>default {a}</Mid><Mid /><Mid><b slot="y">not y</b></Mid><button onclick={() => { a = 'changed' }}>x</button>
