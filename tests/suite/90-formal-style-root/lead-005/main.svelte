<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section><Child>{#each [1] as _}{#each [1,2] as _}t{/each}{/each}<b class="c" slot="x">t</b></Child><span class="a">t</span><Child>{#if off}<i>t</i>{:else}{#each [] as _}<p class="a">t</p><i class="c">t</i>{/each}{/if}<section class="c"><p>t</p></section><i slot="x">t</i></Child><i class="probe"></i>

<style>
	:root ~ i {
		border-top-style: dotted;
	}
	:root + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
