<svelte:window on:ping={() => console.log('window')} />
<svelte:document on:ping={() => console.log('document')} />
<svelte:body on:ping={() => console.log('body')} />
