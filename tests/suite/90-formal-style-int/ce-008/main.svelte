<script>
	let on = $state(true);
	let off = $state(false);
</script>

<x-el>{#if off}<p slot="y">t</p>{:else}t{/if}{#if on}{#each [1,2] as _}t{/each}<div><div class="b">t</div>t<div class="a">t</div></div>{:else}{#if on}t{:else}t{/if}<p slot="y">t</p>{/if}<span>t</span></x-el><x-el>{#each [] as _}<p class="a" slot="y">t</p>{/each}<div class="b">t</div><div class="a" slot="y"><span>t</span></div></x-el><x-el><section class="b">t</section><i>t</i><i class="a" slot="y">t</i>{#if on}t{:else}<p class="a">t</p>{#each [1,2] as _}<span class="b">t</span><span class="b">t</span>{:else}<p class="a" slot="x">t</p>{/each}{/if}</x-el><span>t</span><i class="probe"></i>

<style>
	.b + i + .a {
		border-top-style: dotted;
	}
	x-el + x-el + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
