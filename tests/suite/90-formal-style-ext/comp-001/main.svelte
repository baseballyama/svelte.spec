<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>t<b class="b">t</b>{#if on}<section class="a">tt</section>{#key on}t{/key}{/if}</Child><div class="a">t</div><Child>{#each [] as _}{#each [1,2] as _}tt{/each}<section class="a"><b>t</b></section>{:else}{#if on}tt{:else}<p class="b">t</p><div class="a">t</div>{/if}{/each}</Child><i class="probe"></i>

<style>
	b ~ .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
