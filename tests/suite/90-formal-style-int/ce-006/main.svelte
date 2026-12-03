<script>
	let on = $state(true);
	let off = $state(false);
</script>

<x-el><i class="b">t</i>t<div>t</div>{#if on}<span slot="x">t</span>{:else}<span>t</span>{#each [1,2] as _}t{/each}{/if}</x-el>{#if on}<x-el><div slot="x">tt</div><div class="b" slot="x">t</div>{#if off}<span>t</span><i class="a" slot="y">t</i>{:else}<section class="a">t</section>{/if}{#each [1,2] as _}t{:else}t{/each}</x-el>{:else}t<i class="b">t</i>{/if}t<i class="probe"></i>

<style>
	div + .a {
		border-top-style: dotted;
	}
	section + div + x-el {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
