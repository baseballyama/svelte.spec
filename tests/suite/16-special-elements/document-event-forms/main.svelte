<script>let f = () => {}; let onkeyup = f;</script>
<svelte:document onclick={f} onkeydown="{f}" {onkeyup} onclickcapture={f} />
