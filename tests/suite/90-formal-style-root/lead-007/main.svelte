<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><Child><b class="c" slot="x">t</b>{#if on}{#each [1] as _}tt{/each}{:else}{#each [1] as _}<i>t</i>{:else}t{/each}{#if on}<p class="a">t</p><div>t</div>{:else}<div class="c">t</div><i>t</i>{/if}{/if}</Child><section><div class="a">t</div></section><i class="probe"></i>

<style>
	:root + i {
		border-top-style: dotted;
	}
	:root ~ section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
