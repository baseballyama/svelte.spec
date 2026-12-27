export const a = 'a‮b‮c';
export const b = 'plain';
export const c = `⁦x${b}y${b}‪`;
export const d = [/‪/.source, 'plain'];
// svelte-ignore bidirectional_control_characters
export const e = '‫';
