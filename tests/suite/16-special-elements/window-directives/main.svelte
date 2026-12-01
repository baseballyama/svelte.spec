<script>let w = 0; let el; function a() {} function f() {}</script>
<svelte:window bind:innerWidth={w} bind:this={el} use:a {@attach a} on:resize={f} />
