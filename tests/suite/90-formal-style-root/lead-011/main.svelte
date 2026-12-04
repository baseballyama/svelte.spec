<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><span class="c">t</span><span>t</span><Child>{#each [1] as _}tt{/each}<p class="c">t</p>{#each [1,2] as _}t{:else}t{/each}<i class="c" slot="x">t</i></Child></section>t<p>t</p><i class="probe"></i>

<style>
	:root ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
