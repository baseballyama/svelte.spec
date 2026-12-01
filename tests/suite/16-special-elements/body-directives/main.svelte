<script>function act() {} function f() {}</script>
<svelte:body onmouseenter={f} onmouseleave="{f}" use:act {@attach act} on:click={f} />
