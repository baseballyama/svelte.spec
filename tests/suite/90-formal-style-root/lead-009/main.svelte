<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="a" slot="x">t</p>{#each [1,2] as _}{#if on}t{:else}<div class="a">t</div>t{/if}<span class="c">t</span>{/each}{#if off}<section>tt</section>{/if}<i>t</i></Child><div class="a">t</div><Child>{#if off}<i class="c">t</i>{/if}<p class="a">t</p><i class="c" slot="x">t</i></Child>t<i class="probe"></i>

<style>
	:root + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
