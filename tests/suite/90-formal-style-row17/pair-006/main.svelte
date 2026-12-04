<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c">t</div><div><span class="a">t</span><Child>{#each [] as _}t{/each}<section>t</section><p slot="x">t</p></Child></div>{#each [1,2] as _}<div><Child><b class="c" slot="x">t</b><p class="c">t</p></Child><Child><i class="a" slot="x">t</i>t<i>t</i></Child></div>{/each}<i class="probe"></i>

<style>
	:root + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
