<script>let a; let v; function act() {} function f() {}</script>
<svelte:document onvisibilitychange={f} bind:activeElement={a} bind:fullscreenElement={a} bind:pointerLockElement={a} bind:visibilityState={v} use:act {@attach act} on:click={f} />
